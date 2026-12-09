module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Base
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Both affine channels of an interior point of the original native radius -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)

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

/-- The original inverse preparation and its paired affine images at a strict interior radial clock.

The input is the actual interpolation toward the supplied signed rim
point. The retained chart samples supply the same unit in both-channel
recovery, and the base channel keeps its exact exterior reading.
-/
public structure RadialImages
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : Rational) (inside : 0 < clock ∧ clock < 1) where
  /-- The radial geometric parameter interpolated at the supplied clock. -/
  parameter : {value : GeometricApproximation // value = entry.radialParameter clock}
  /-- The progressive chart input preparation on the retained radial parameter. -/
  samples : Coordinates.Progressive.InputPreparation (charts.coordinates entry.component) parameter.val
    (fun stage => Eq.mpr (congrArg (fun value : GeometricApproximation =>
      (charts.coordinates entry.component).box.Contains (value.sample stage)) parameter.property)
      (entry.radialParameter_inside clock ⟨inside.1.le, inside.2.le⟩ stage))
  /-- The scaled exterior base point outside the ambient box. -/
  base : {value : Canonical // value = scale (clock ^ curve.infinityBasePower)⁻¹ entry.point.val ∧
    ¬ saved.framed.bank.ambient.Contains value}
  /-- The apartness certificate for the retained radial parameter process. -/
  apart : PossibleApart (CoherentNamed.ofApproximation parameter.val.toApproximation).name.process
  /-- The paired affine chart images produced from the retained parameter and samples. -/
  images : {value : CoherentNamed × CoherentNamed //
    value = charts.image entry.component parameter.val samples.samples apart}
  /-- The named equivalence identifying the base image with the exact exterior base point. -/
  baseEquivalent : NamedEquivalent images.val.1.name (CoherentNamed.Coherence.exact base.val).name

/-- Materialize both affine channels using the native radial input and actual retained inverse chart.

The chosen rim point remains the original signed observation. Its radial
input and inverse unit preparations are evaluated once, with the same
original base certificate used for the displayed affine pair.
-/
public def prepareRadialImages
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (clock : Rational) (inside : 0 < clock ∧ clock < 1) : entry.RadialImages clock inside :=
  let interior := entry.prepareRadialInterior clock inside
  let parameter := interior.1
  let samples := interior.2
  let base := entry.radialBaseImage clock inside parameter
  let images := charts.image entry.component parameter.val samples.samples base.2.1
  ⟨parameter, samples, base.1, base.2.1, ⟨images, rfl⟩,
    (preparedBase_equivalent curve parameter.val base.2.1).trans base.2.2⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
