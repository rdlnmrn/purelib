module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds.ComponentRootDomain.Affine
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds.ComponentRoot.Domain
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings

/-! # One fixed inverse domain on the original signed higher-power boundary occurrence -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation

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

/-- The retained root track, coordinate bank and affine domain of an original higher-power boundary point. -/
@[expose] public def FixedHigherDomain
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (higherPower : 2 ≤ curve.infinityBasePower) : Type :=
  let roots := (entry.cacheHeader.higherRoots higherPower).val
  let position := entry.position.val
  let radicand := coordinatePolynomial.eval roots.radicandSite.center
  (track : {value : Power.Track radicand roots.degree.val
    (largeSquareBox (Power.Gaussian.rootPolynomial radicand roots.degree.val)) //
      value.initial.box.Refines (charts.coordinates position.1).box}) ×
  (bank : Power.Track.Neighborhood.Coordinates
    (Power.Track.Neighborhood.ofTrack roots.radicandSite track.val roots.degreeTwo)) ×
    {domain : Box.Neighborhood.ReciprocalRegion bank.box entry.point.val⁻¹ //
      domain.val.StrictContains entry.point.val}

set_option cleanup.letToHave false in
/-- Prepare one fixed affine inverse domain on this signed point's actual higher-power root.

The same cached higher root family and the stored component-local position
select the original bounded root index. The returned track, coordinate
bank and affine region are retained values at the original signed point.
-/
public def prepareFixedHigherDomain
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (higherPower : 2 ≤ curve.infinityBasePower) :
    entry.FixedHigherDomain higherPower :=
  let roots := (entry.cacheHeader.higherRoots higherPower).val
  let position := entry.position.val
  let index := roots.nativeIndex position.1 position.2
  let track := roots.prepareComponentTrack position.1 index
  ⟨track, roots.prepareComponentAffineDomain position.1 track⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
