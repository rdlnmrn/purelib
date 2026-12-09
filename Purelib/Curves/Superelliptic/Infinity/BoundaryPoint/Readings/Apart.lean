module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates.Value
public import Purelib.RootIsolation.Power.MeshCoords.Value

/-! # The original signed boundary Point's uniform ordinary division floor -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt (UniformPayment)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Certify the signed Point’s actual ordinary-sheet sample tail using its retained source cell payment.

The original occurrence determines the closed region and oriented edge
owner. The stored ordinary readings already name the selected sheet.
One original region payment can be consumed at any clock of that source.
-/
public def ordinaryApartTail
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) {floor : Nat}
    (ordinary : UniformPayment (saved.meshes.faces.regularAt (saved.occurrences.get source).face).clearance floor) :
    GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings) :=
  let occurrence := saved.occurrences.get source
  EdgeBank.Entry.Samples.uniformApartTail (bank := saved.meshes.refined.moves occurrence.face)
    (member := occurrence.bank_member) (inside := EdgeBank.Entry.orientedTime_inside occurrence.entry.2 endpoint.inside)
    ordinary entry.readings

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
