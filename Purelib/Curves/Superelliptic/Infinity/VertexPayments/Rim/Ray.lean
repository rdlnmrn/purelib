module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Ray
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Ray
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Ray
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Affine base images at the exterior rays of a signed fine perimeter -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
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

/-- Retain the signed coarse endpoint and its named radial base at a physical fine ray hit.

The coarse position is decoded from the actual hit in the fine
perimeter. The scheduled Point is read at the original signed
subdivision clock and retains its source, coordinates and sheet.
Its actual selected component equals the original paid anchor component.
-/
@[expose] public def ExteriorRayBase
    (ray : fineOccurrences.ExteriorRay query)
    (position : {value : Fin saved.sources.positions.length × Fin (2 ^ extra) //
      value = FrameSources.refinementCoordinates saved.sources fineSources ray.2.1})
    {coordinates : Occurrence.Coordinates (saved.occurrences.get position.val.1)}
    (payments : SourceVertexPayments saved branch position.val.1 coordinates sheet initial requested bank)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get position.val.1)
      extra sheet intervals) : Type _ :=
  let index := Fin.cast word.edges_length.symm position.val.2
  let endpoint : Subdivision.Endpoint :=
    ⟨word.localParameter index ray.2.2.val, word.localParameter_inside index ray.2.2.property.1⟩
  (owner : ScheduledPoint payments endpoint) ×
    (point : {value : ComponentPoint saved saved.radius.payment position.val.1 coordinates sheet requested endpoint //
      value = ScheduledPoint.point payments owner ∧ value.component = payments.values.endpoints.val.1.component}) ×
    point.val.NamedRayBase ray.1.2.val.1 query

/-- Use the actual original scheduled Point to prepare the named affine base of the selected hit. -/
public def prepareExteriorRayBase
    (ray : fineOccurrences.ExteriorRay query)
    (position : {value : Fin saved.sources.positions.length × Fin (2 ^ extra) //
      value = FrameSources.refinementCoordinates saved.sources fineSources ray.2.1})
    {coordinates : Occurrence.Coordinates (saved.occurrences.get position.val.1)}
    (payments : SourceVertexPayments saved branch position.val.1 coordinates sheet initial requested bank)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get position.val.1) extra sheet intervals) :
    ExteriorRayBase ray position payments word := by
  let index := Fin.cast word.edges_length.symm position.val.2
  let endpoint : Subdivision.Endpoint :=
    ⟨word.localParameter index ray.2.2.val, word.localParameter_inside index ray.2.2.property.1⟩
  let owner : ScheduledPoint payments endpoint :=
    atScheduledClock curve products charts rows retained payments endpoint
  let point : ComponentPoint saved saved.radius.payment position.val.1 coordinates sheet requested endpoint :=
    ScheduledPoint.point payments owner
  have onRay :
      (saved.occurrences.get position.val.1).point endpoint.parameter = scale ray.1.2.val.1 query := by
    rcases position with ⟨picked, read⟩
    subst picked
    exact FrameSources.subdivision_ray_parameter saved.occurrences fineOccurrences ray word
  let base := point.prepareNamedRayBase ray.1.2.val.1 ray.1.2.property.1 ray.1.2.property.2.1 query onRay
  exact ⟨owner, ⟨point, rfl, ScheduledPoint.component_eq_anchor payments owner⟩, base⟩

end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
