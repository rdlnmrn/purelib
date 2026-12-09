module

import Purelib.Curves.Superelliptic.Infinity.Orbit.ExteriorRay.Selection
public import Purelib.Curves.Superelliptic.Infinity.Orbit.ExteriorRay
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # The named images and certified actual chart of an exterior seed -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors (Occurrence)
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested extra : Nat}
  {fine : Refinement saved.meshes.cells (saved.meshes.cells.depth + extra)}
  {fineExteriors : Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : VertexBank fine} {fineIdentified : fineSewing.Vertices fineVertices}
  {fineMeshes : fineIdentified.Meshes} {fineAssembly : Incidence fineMeshes}
  {fineNeighbors : saved.meshes.faces.NeighborBank} {fineSides : fineSewing.Sides fineNeighbors}
  {fineBoundary : fineAssembly.BoundaryPreparation fineSides}
  {fineSources : fineBoundary.FrameSources saved.framed.frame saved.framed.exterior}
  {fineRegulars : DependentVector (fun row : Fin fineSources.entries.length =>
    {face : Fin saved.meshes.faces.regulars.length //
      (saved.meshes.faces.regularAt face).cell = (fineSources.entries[row.val]'row.isLt).1})}
  {fineActions : fineSources.Actions fineRegulars}
  {fineWords : DependentVector (fun row =>
    fineSources.Word (2 ^ (saved.meshes.cells.depth + extra)) rfl row (fineRegulars.get row))}
  {fineNative : DependentVector (fun row => (fineWords.get row).Prefixes)}

variable {fineOccurrences : fineSources.SourceOccurrences}
  {finePrefixes : FrameSources.Prefixes fineActions}

set_option genInjectivity false in
/-- The named exterior parameter and two original affine images at a supplied paid seed.

The actual scheduled chart and its positive radial parameter remain the
inputs to the two affine names. The same inverse samples and apartness
certify the full chart image and the retained affine-base comparison.
-/
public structure NamedExteriorAtSeed (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (query : Canonical) where
  /-- The infinity component chart matching the anchor position of the supplied seed. -/
  component : {value : Fin products.components.components.length // value = (anchorPosition payments seed).1}
  /-- The radial geometric parameter certified to remain inside the selected chart box. -/
  parameter : {value : GeometricApproximation //
    ∀ stage, (charts.coordinates component.val).box.Contains (value.sample stage)}
  /-- The progressive chart inverse preparation on the retained radial parameter. -/
  samples : Coordinates.Progressive.InputPreparation (charts.coordinates component.val) parameter.val
    parameter.property
  /-- The apartness certificate for the retained radial parameter process. -/
  apart : PossibleApart (CoherentNamed.ofApproximation parameter.val.toApproximation).name.process
  /-- The paired affine chart images produced from the retained parameter and inverse samples. -/
  names : {value : CoherentNamed × CoherentNamed //
    value = charts.image component.val parameter.val samples.samples apart}
  /-- The named equivalence identifying the affine base image with the exact query point. -/
  baseEquivalent : NamedEquivalent names.val.1.name (CoherentNamed.Coherence.exact query).name

/-- The actual named ray parameter stays in its original chart's coordinate box. -/
private theorem exteriorRayParameter_inside
    (payments : SourcePayments saved initial requested)
    (fineIncoming : FrameSources.Incoming fineWords finePrefixes fineNative)
    (position : Position finePrefixes.components)
    {query : Canonical} (ray : fineOccurrences.ExteriorRay query)
    (intervals : List Subdivision.ParameterEdge)
    (result : payments.ExteriorRayImages fineIncoming position ray intervals) (stage : Nat) :
    (charts.coordinates result.2.1.2.1.val.component).box.Contains (result.2.1.2.2.parameter.val.sample stage) := by
  let point := result.2.1.2.1.val
  let radial := result.2.1.2.2
  let parameter := radial.parameter
  exact Eq.mpr (congrArg (fun value : GeometricApproximation =>
    (charts.coordinates point.component).box.Contains (value.sample stage)) parameter.property)
    (point.namedRadialParameter_inside radial.clock stage)

/-- Keep the given chart parameter, inverse samples and names together under their existing certificate. -/
private def packNamedExteriorAtSeed (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (query : Canonical) (component : Fin products.components.components.length)
    (chart : component = (anchorPosition payments seed).1)
    (parameter : GeometricApproximation)
    (inside : ∀ stage, (charts.coordinates component).box.Contains (parameter.sample stage))
    (samples : Coordinates.Progressive.InputPreparation (charts.coordinates component) parameter inside)
    (apart : PossibleApart (CoherentNamed.ofApproximation parameter.toApproximation).name.process)
    (names : {value : CoherentNamed × CoherentNamed //
      value = charts.image component parameter samples.samples apart})
    (baseRead : NamedEquivalent names.val.1.name (CoherentNamed.Coherence.exact query).name) :
    NamedExteriorAtSeed payments seed query :=
  ⟨⟨component, chart⟩, ⟨parameter, inside⟩, samples, apart, names, baseRead⟩

/-- Read the original actual chart, radial parameter and both names from an already prepared ray. -/
public def ExteriorRayImages.namedAtSeed
    (payments : SourcePayments saved initial requested)
    (fineIncoming : FrameSources.Incoming fineWords finePrefixes fineNative)
    (position : Position finePrefixes.components) (seed : Fin sheets)
    (seedRead : finePrefixes.components.read position = seed)
    {query : Canonical} (ray : fineOccurrences.ExteriorRay query)
    (intervals : List Subdivision.ParameterEdge)
    (result : payments.ExteriorRayImages fineIncoming position ray intervals) :
    NamedExteriorAtSeed payments seed query :=
  packNamedExteriorAtSeed payments seed query result.2.1.2.1.val.component
    (ExteriorRayImages.component_seed payments fineIncoming position seed seedRead ray intervals result)
    result.2.1.2.2.parameter.val (exteriorRayParameter_inside payments fineIncoming position ray intervals result)
    result.2.2.val.1 result.2.1.2.2.apart result.2.2.val.2.1 result.2.2.val.2.2

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
