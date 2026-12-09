module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Transport
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Realization
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame

/-!
# Parameter frames of retained boundary-point headers

The same header retains the parameter streams and complete original frame.
The original realization and its readbacks transport that same frame through
its point and degree equalities.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Comparison)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section ParameterFrameHeaders

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment first last : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace ComponentPoint.CacheHeader

/-- Read the same positive parameter degree from the complete original cache header. -/
@[expose] def degree (header : CacheHeader saved payment source requested endpoint) :
    {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower} :=
  Roots.degree (point := header.point) header.roots

/-- Read the whole original realization retained in that same header, without a new preparation. -/
@[expose] def original (header : CacheHeader saved payment source requested endpoint) :
    Frame.Realization header.point.val⁻¹ header.degree.val :=
  Realization.actual (point := header.point) (roots := header.roots) (inputs := header.inputs) header.realization

/-- Read the actual parameter stream retained by the complete original endpoint header. -/
def parameter (header : CacheHeader saved payment source requested endpoint)
    (index : Fin header.degree.val.value) : GeometricApproximation :=
  Inputs.parameter header.inputs index

/-- The header parameter reads the identical original input at the supplied native index. -/
theorem parameter_eq_input (header : CacheHeader saved payment source requested endpoint)
    (index : Fin header.degree.val.value) :
    header.parameter index = Inputs.parameter header.inputs index := (rfl)

/-- Compare the saved input parameter to the same retained coherent root at its native index. -/
def parameter_equivalent_retained (header : CacheHeader saved payment source requested endpoint)
    (index : Fin header.degree.val.value) :
    NamedEquivalent (CoherentNamed.ofApproximation (header.parameter index).toApproximation).name
      (Realization.value header.realization index).name :=
  Realization.equivalent header.realization index

/-- The same saved header parameter satisfies its original root degree and reciprocal-point equation. -/
def parameter_equation (header : CacheHeader saved payment source requested endpoint)
    (index : Fin header.degree.val.value) :
    Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation (header.parameter index).toApproximation)
      header.degree.val.value header.point.val⁻¹ :=
  Provenance.Power.PowerIdentity.transport
    (second := CoherentNamed.ofApproximation (header.parameter index).toApproximation)
    (Power.Occurrence.equation header.original.1 (header.original.2.val.owners index))
    (Realization.original_equivalent header.realization index)

/-- Transport only the scalar and degree indices of the same retained original header realization.

The actual original frame is projected from the stored realization. The
source and root-degree readbacks change its indices together, preserving
its complete owners, programs and original finite label order.
-/
@[expose] def frameAt (header : CacheHeader saved payment source requested endpoint)
    (commonDegree : Nat.Positive.RootDegree) (degreeRead : header.degree.val = commonDegree) (parameter : Canonical)
    (parameterRead : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹) :
    Frame.Realization parameter commonDegree :=
  let original := header.original
  let byDegree := Eq.mp (congrArg (fun value : Nat.Positive.RootDegree =>
    Frame.Realization header.point.val⁻¹ value) degreeRead) original
  let byPoint := Eq.mp (congrArg (fun point : Canonical => Frame.Realization point commonDegree)
    (congrArg (fun point : Canonical => point⁻¹) header.point.property.1)) byDegree
  Eq.mpr (congrArg (fun point : Canonical => Frame.Realization point commonDegree) parameterRead) byPoint

/-- Equal complete retained headers have the same scalar-indexed original frame.

Both degree proofs refer to the same supplied positive degree. Equality
transports only the complete header value; proof irrelevance identifies
its scalar readbacks without inspecting any numerical preparation.
-/
theorem frameAt_congr
    (firstHeader lastHeader : CacheHeader saved payment source requested endpoint)
    (same : firstHeader = lastHeader) (commonDegree : Nat.Positive.RootDegree)
    (firstRead : firstHeader.degree.val = commonDegree) (lastRead : lastHeader.degree.val = commonDegree)
    (parameter : Canonical)
    (parameterRead : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹) :
    firstHeader.frameAt commonDegree firstRead parameter parameterRead =
      lastHeader.frameAt commonDegree lastRead parameter parameterRead := by
  cases same
  rfl

/-- Read the original frame's two scalar transports from the supplied complete header fields.

The Point, roots, inputs, matching and realization remain actual value
arguments. The equation unfolds only their header projections and the
existing degree/point transports, retaining the original realization.
-/
theorem frameAt_ofData
    (point : Point saved payment source endpoint)
    (roots : Roots (requested := requested) point) (inputs : Inputs (point := point) roots)
    (matched : Matching (point := point) roots inputs)
    (realization : Realization (point := point) roots inputs)
    (commonDegree : Nat.Positive.RootDegree) (degreeRead : (Roots.degree roots).val = commonDegree)
    (parameter : Canonical)
    (parameterRead : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹) :
    (ofData point roots inputs matched realization).frameAt commonDegree degreeRead parameter parameterRead =
      Eq.mpr (congrArg (fun value : Canonical => Frame.Realization value commonDegree) parameterRead)
        (Eq.mp (congrArg (fun value : Canonical => Frame.Realization value commonDegree)
          (congrArg (fun value : Canonical => value⁻¹) point.property.1))
          (Eq.mp (congrArg (fun value : Nat.Positive.RootDegree => Frame.Realization point.val⁻¹ value) degreeRead)
            (Realization.actual (point := point) (roots := roots) (inputs := inputs) realization))) := by
  rfl

end ComponentPoint.CacheHeader

namespace ComponentPoint

/-- Whole-Point payment transport retains the identical original parameter degree. -/
theorem atPayment_degree (same : first = last)
    (entry : ComponentPoint saved first source coordinates sheet requested endpoint) :
    (atPayment same entry).roots.degree.val = entry.roots.degree.val := by
  cases same
  rfl

/-- An actual Point's original-frame readback depends only on its same complete retained header. -/
theorem frameAt_of_header
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (header : CacheHeader saved payment source requested endpoint) (same : cacheHeader entry = header)
    (commonDegree : Nat.Positive.RootDegree) (entryDegree : entry.roots.degree.val = commonDegree)
    (headerDegree : header.degree.val = commonDegree) (parameter : Canonical)
    (parameterRead : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹) :
    entry.frameAt commonDegree entryDegree parameter parameterRead =
      header.frameAt commonDegree headerDegree parameter parameterRead := by
  cases entry
  cases same
  rfl

/-- The same whole-Point payment transport preserves its complete original frame readback. -/
theorem atPayment_frameAt (same : first = last)
    (entry : ComponentPoint saved first source coordinates sheet requested endpoint)
    (commonDegree : Nat.Positive.RootDegree) (firstDegree : entry.roots.degree.val = commonDegree)
    (lastDegree : (atPayment same entry).roots.degree.val = commonDegree) (parameter : Canonical)
    (parameterRead : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹) :
    (atPayment same entry).frameAt commonDegree lastDegree parameter parameterRead =
      entry.frameAt commonDegree firstDegree parameter parameterRead := by
  cases same
  rfl

end ComponentPoint

end ParameterFrameHeaders

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
