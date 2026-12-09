module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Ray
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Scale
import Purelib.Geometry.Rational.Affine

/-! # The original signed coarse clock of a selected fine exterior ray -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Riemann.Branches

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

variable {sheets depth extra : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {coarse : Refinement cells depth} {fine : Refinement cells (depth + extra)}
  {coarseExteriors : Exteriors coarse} {fineExteriors : Exteriors fine}
  {coarseSewing : coarseExteriors.Sewing} {fineSewing : fineExteriors.Sewing}
  {coarseVertices : VertexBank coarse} {fineVertices : VertexBank fine}
  {coarseIdentified : coarseSewing.Vertices coarseVertices}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {coarseMeshes : coarseIdentified.Meshes} {fineMeshes : fineIdentified.Meshes}
  {coarseAssembly : Incidence coarseMeshes} {fineAssembly : Incidence fineMeshes}
  {coarseNeighbors fineNeighbors : faces.NeighborBank}
  {coarseSides : coarseSewing.Sides coarseNeighbors} {fineSides : fineSewing.Sides fineNeighbors}
  {coarseBoundary : coarseAssembly.BoundaryPreparation coarseSides}
  {fineBoundary : fineAssembly.BoundaryPreparation fineSides}
  {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}

variable {original : coarseBoundary.FrameSources frame walk}
  {refined : fineBoundary.FrameSources frame walk}

/-- Interpolation in the original signed source reaches the exact exterior ray hit.

The retained fine source is decoded into its same coarse source and
bounded dyadic child. The supplied native subdivision uses that signed
source. Its actual child clock maps to the same point and radial factor.
-/
public theorem subdivision_ray_parameter (originalOccurrences : original.SourceOccurrences)
    (refinedOccurrences : refined.SourceOccurrences) {query : Canonical}
    (ray : refinedOccurrences.ExteriorRay query)
    {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors
      (originalOccurrences.get (refinementCoordinates original refined ray.2.1).1) extra sheet intervals) :
    let position := refinementCoordinates original refined ray.2.1
    let index := Fin.cast word.edges_length.symm position.2
    (originalOccurrences.get position.1).point (word.localParameter index ray.2.2.val) =
      scale ray.1.2.val.1 query := by
  let position := refinementCoordinates original refined ray.2.1
  let index := Fin.cast word.edges_length.symm position.2
  let clock := ray.2.2.val
  let child := word.childOccurrence index
  let picked := word.selected index
  have owner : refinedOccurrences.get ray.2.1 = child :=
    (congrArg refinedOccurrences.get (refinementSource_coordinates original refined ray.2.1)).symm.trans
      (subdivision_child originalOccurrences refinedOccurrences position.1 word position.2)
  have key : child.key = EdgeBank.signedKey picked.1 picked.2 :=
    (word.childOccurrence_key index).trans (word.2.val.getElem_key index).symm
  have reading : child.point clock = picked.1.signedPoint picked.2 clock :=
    (child.point_eq clock).trans ((congrArg (fun pair : Canonical × Canonical =>
      line pair.1 (pair.2 - pair.1) clock) key).trans (picked.1.signedPoint_eq picked.2 clock).symm)
  exact (word.selected_point index clock).symm.trans
    (reading.symm.trans ((congrArg (fun occurrence => occurrence.point clock) owner).symm.trans ray.2.2.property.2.1))

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
