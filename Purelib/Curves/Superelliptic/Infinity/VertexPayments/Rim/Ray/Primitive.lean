module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Rim.Ray
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.NamedRayPrimitive.Path
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.NamedRay.Primitive
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.Data.Gaussian.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # The original signed coarse rim and radial increments in one selected infinity primitive -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors (Occurrence)
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation
open SourceComponentSampling (BranchPayments)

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
  {sheet : Fin sheets} {branch : BranchPayments retained saved.radius}
  {bank : Fibres.ParameterBank saved requested} {intervals : List Subdivision.ParameterEdge}

variable {fineOccurrences : fineSources.SourceOccurrences} {query : Canonical}

/-- Attach the signed original source to an already paid primitive stage of the actual exterior-ray result.

The retained rim result supplies the exact coarse-to-ray component
equality. The extension uses the stored source Point and the same
selected primitive stage to join the two increments at the signed rim.
-/
public def extendExteriorRayPrimitivePath
    (ray : fineOccurrences.ExteriorRay query)
    (position : {value : Fin saved.sources.positions.length × Fin (2 ^ extra) //
      value = FrameSources.refinementCoordinates saved.sources fineSources ray.2.1})
    {coordinates : Occurrence.Coordinates (saved.occurrences.get position.val.1)}
    (payments : SourceVertexPayments saved branch position.val.1 coordinates sheet initial requested bank)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get position.val.1) extra sheet intervals)
    (base : ExteriorRayBase (sheets := sheets) (curve := curve) (products := products) (charts := charts)
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart) (saved := saved)
      (initial := initial) (requested := requested) (extra := extra)
      (fine := fine) (fineExteriors := fineExteriors) (fineSewing := fineSewing) (fineVertices := fineVertices)
      (fineIdentified := fineIdentified) (fineMeshes := fineMeshes) (fineAssembly := fineAssembly)
      (fineNeighbors := fineNeighbors) (fineSides := fineSides) (fineBoundary := fineBoundary)
      (fineSources := fineSources) (sheet := sheet) (branch := branch) (bank := bank) (intervals := intervals)
      (fineOccurrences := fineOccurrences) (query := query) ray position (coordinates := coordinates)
      payments word)
    {rimStage rayStage : Nat} {request : CertifiedProgram.Request}
    (stage : base.2.1.val.NamedRayPrimitiveStage base.2.2 rimStage rayStage request)
    (sourceStage : Nat) :=
  ComponentPoint.extendNamedRayPrimitivePath payments.values.endpoints.val.1 base.2.1.val base.2.2
    base.2.1.property.2 stage sourceStage

end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
