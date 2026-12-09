module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.FixedDomain

/-! # Exact affine box of the retained signed boundary domain -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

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

namespace FixedHigherDomain

variable {entry : ComponentPoint saved payment source coordinates sheet requested endpoint}
  {higherPower : 2 ≤ curve.infinityBasePower}

/-- Read the same affine box retained by the chosen original higher-power inverse domain. -/
@[expose] public def affineBox (fixed : entry.FixedHigherDomain higherPower) : Box :=
  fixed.2.2.val.val

/-- The exact original affine boundary point lies strictly inside its same retained box. -/
public theorem affinePoint_inside (fixed : entry.FixedHigherDomain higherPower) :
    fixed.affineBox.StrictContains entry.point.val :=
  fixed.2.2.property

end FixedHigherDomain
end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
