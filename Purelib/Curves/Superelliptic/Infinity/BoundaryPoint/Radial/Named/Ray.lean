module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Image
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic

/-! # Affine base coordinate of a named infinity ray -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)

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

/-- The exact affine base image of a point at the named positive clock of an exterior ray.

The clock retains the power root of the measured ray factor. The same
parameter and apartness witness determine the inverse-power image.
-/
public structure NamedRayBase
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (factor : Rational) (query : Canonical) where
  /-- The radial power-root clock of the supplied positive ray factor. -/
  clock : entry.RadialClock factor
  /-- The named radial parameter evaluated at the retained radial clock. -/
  parameter : {value : GeometricApproximation // value = entry.namedRadialParameter clock}
  /-- The apartness certificate for the retained radial parameter process. -/
  apart : PossibleApart (CoherentNamed.ofApproximation parameter.val.toApproximation).name.process
  /-- The named equivalence identifying the progressive base image with the exact query point. -/
  baseEquivalent :
    NamedEquivalent (progressiveBase curve parameter.val apart).name (CoherentNamed.Coherence.exact query).name

/-- Prepare the affine base image at the original positive power root of the ray factor. -/
public def prepareNamedRayBase
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (factor : Rational) (positive : 0 < factor) (bounded : factor ≤ 1) (query : Canonical)
    (ray : (saved.occurrences.get source).point endpoint.parameter = Scale.scale factor query) :
    entry.NamedRayBase factor query :=
  let clock := entry.prepareRadialClock factor positive bounded
  let parameter := entry.namedRadialParameter clock
  let same : {value : GeometricApproximation // value = entry.namedRadialParameter clock} := ⟨parameter, rfl⟩
  let apart := entry.namedRadialParameter_apart clock same
  ⟨clock, same, apart, entry.namedRadialBase_equivalent clock same apart query ray⟩

/-- The two affine channels computed from a retained named exterior-ray parameter.

The original component's inverse samples are shared by the two channels.
The base comparison uses the parameter's existing named ray equality.
-/
@[expose] public def NamedRayImages
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {factor : Rational} {query : Canonical} (base : entry.NamedRayBase factor query) : Type _ :=
  (samples : Coordinates.Progressive.InputPreparation (charts.coordinates entry.component) base.parameter.val
    (fun stage => Eq.mpr (congrArg (fun value : GeometricApproximation =>
      (charts.coordinates entry.component).box.Contains (value.sample stage)) base.parameter.property)
      (entry.namedRadialParameter_inside base.clock stage))) ×
  (images : {value : CoherentNamed × CoherentNamed //
    value = charts.image entry.component base.parameter.val samples.samples base.apart}) ×
  NamedEquivalent images.val.1.name (CoherentNamed.Coherence.exact query).name

/-- Compute both native affine channels without preparing the named radial clock or parameter again. -/
public def prepareNamedRayImages
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {factor : Rational} {query : Canonical} (base : entry.NamedRayBase factor query) :
    entry.NamedRayImages base :=
  let parameter := base.parameter
  let component := entry.component
  let actual := charts.realization component
  let polynomial := retained.polynomial
  let inside := fun stage => Eq.mpr (congrArg (fun value : GeometricApproximation =>
    (charts.coordinates component).box.Contains (value.sample stage)) parameter.property)
    (entry.namedRadialParameter_inside base.clock stage)
  let samples := Coordinates.Progressive.prepareInput polynomial.val polynomial.property curve.rootDegree
    charts.site.val actual.val.1 (charts.coordinates component) parameter.val inside
  let images := charts.image component parameter.val samples.samples base.apart
  ⟨samples, ⟨images, rfl⟩, (preparedBase_equivalent curve parameter.val base.apart).trans base.baseEquivalent⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
