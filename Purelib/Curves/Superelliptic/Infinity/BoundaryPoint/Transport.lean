module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Original point headers and payment transport

A point moves along equality of its radius payment with its signed
programs and complete dependent parameter and frame header retained.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointPaymentTransport

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {first last : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace ComponentPoint

/-- Transport the same complete Point along equality of its original radius-payment owner.

Every original field moves together. The retained observation and both
program channels are unchanged; no Point, parameter, frame or comparison
producer occurs in this exact index transport.
-/
@[expose] def atPayment (same : first = last)
    (entry : ComponentPoint saved first source coordinates sheet requested endpoint) :
    ComponentPoint saved last source coordinates sheet requested endpoint :=
  Eq.mp (congrArg (fun payment : OuterRadius retained extra =>
    ComponentPoint saved payment source coordinates sheet requested endpoint) same) entry

/-- Whole-Point payment transport preserves its original scalar component. -/
theorem atPayment_component (same : first = last)
    (entry : ComponentPoint saved first source coordinates sheet requested endpoint) :
    (atPayment same entry).component = entry.component := by
  cases same
  rfl

/-- Whole-Point payment transport preserves its original component and local position together. -/
theorem atPayment_position (same : first = last)
    (entry : ComponentPoint saved first source coordinates sheet requested endpoint) :
    (atPayment same entry).position.val = entry.position.val := by
  cases same
  rfl

/-- Whole-Point payment transport keeps its complete retained cache header. -/
theorem atPayment_cacheHeader (same : first = last)
    (entry : ComponentPoint saved first source coordinates sheet requested endpoint) :
    HEq (cacheHeader (atPayment same entry)) (cacheHeader entry) := by
  cases same
  rfl

end ComponentPoint

end PointPaymentTransport

section HeaderConstruction

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint.CacheHeader

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length} {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Retain the five original dependent cache fields as one exact header value.

The supplied Point, root family, input bank, matching and complete
realization remain the original values. This constructor only packages
those fields; it performs no root, input, frame or sample preparation.
-/
@[expose] def ofData
    (point : Point saved payment source endpoint)
    (roots : Roots (requested := requested) point)
    (inputs : Inputs (point := point) roots)
    (matched : Matching (point := point) roots inputs)
    (realization : Realization (point := point) roots inputs) :
    CacheHeader saved payment source requested endpoint :=
  ⟨point, roots, inputs, matched, realization⟩

end ComponentPoint.CacheHeader

end HeaderConstruction

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
