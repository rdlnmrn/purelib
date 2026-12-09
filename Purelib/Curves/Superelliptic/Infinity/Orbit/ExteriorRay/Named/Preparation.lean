module

public import Purelib.Curves.Superelliptic.Infinity.Orbit.ExteriorRay.Named
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Named affine preparation at a held exterior ray and seed -/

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
  (fine : {value : Refinement saved.meshes.cells (saved.meshes.cells.depth + extra) //
    RefinesSides saved.meshes.refined value})
  {fineExteriors : Exteriors fine.val} {fineSewing : fineExteriors.Sewing}
  {fineVertices : VertexBank fine.val} {fineIdentified : fineSewing.Vertices fineVertices}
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

/-- Read the first clock of the original signed unit segment. -/
private theorem firstClock : Subdivision.Endpoint.first.parameter = 0 := rfl

/-- Read the last clock of the original signed unit segment. -/
private theorem lastClock : Subdivision.Endpoint.last.parameter = 1 := rfl

/-- Prepare the named affine images at a held ray and certified original seed position.

The actual fine refinement and its certificate stay together. The exact
signed ray is consumed by the original named image procedure once.
-/
public def prepareNamedExteriorAtSeed
    (payments : SourcePayments saved initial requested)
    (fineOccurrences : fineSources.SourceOccurrences)
    (fineIncoming : FrameSources.Incoming fineWords finePrefixes fineNative)
    (seed : Fin sheets)
    (position : {value : Position finePrefixes.components // finePrefixes.components.read value = seed})
    {query : Canonical} (ray : fineOccurrences.ExteriorRay query)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges extra .first .last) :
    NamedExteriorAtSeed payments seed query :=
  let prepared := prepareExteriorRayImagesOnRay (fine := fine.val) payments fineOccurrences fineIncoming
    position.val fine.property .first .last firstClock lastClock intervals intervalsRead ray
  ExteriorRayImages.namedAtSeed (fine := fine.val) payments fineIncoming position.val seed position.property
    ray intervals prepared

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
