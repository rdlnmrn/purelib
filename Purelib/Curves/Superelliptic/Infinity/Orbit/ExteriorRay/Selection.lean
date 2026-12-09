module

public import Purelib.Curves.Superelliptic.Infinity.Orbit.ExteriorRay
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # The original seed chart of an actual named exterior ray -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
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

/-- The existing ray Point is in the paid chart of its saved original seed.

The selected fine component position has a checked label readback. The
same scheduled Point produces both affine channels of the retained ray.
-/
public theorem ExteriorRayImages.component_seed
    (payments : SourcePayments saved initial requested)
    (fineIncoming : FrameSources.Incoming fineWords finePrefixes fineNative)
    (position : Position finePrefixes.components) (seed : Fin sheets)
    (seedRead : finePrefixes.components.read position = seed)
    {query : Canonical} (ray : fineOccurrences.ExteriorRay query)
    (intervals : List Subdivision.ParameterEdge)
    (result : payments.ExteriorRayImages fineIncoming position ray intervals) :
    result.2.1.2.1.val.component = (anchorPosition payments seed).1 := by
  let coarse := FrameSources.refinementCoordinates saved.sources fineSources ray.2.1
  have anchor := payments.source_component (finePrefixes.components.read position) coarse.1
  exact result.2.1.2.1.property.2.trans
    (anchor.trans (congrArg (fun label => (anchorPosition payments label).1) seedRead))

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
