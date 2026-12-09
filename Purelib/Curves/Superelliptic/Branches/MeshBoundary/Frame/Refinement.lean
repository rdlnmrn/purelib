module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides.Refinement
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryCells
import Purelib.Data.List.Flatten
import Purelib.Data.Gaussian.Components.Basic

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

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

/-- The same frame's finer signed key word is the ordered subdivision of its coarse key word.

The supplied source caches use the same ambient frame and coarse cell
preparation. Their retained endpoint intervals identify the same ordered
cell-side table. Expansion of each actual box side then preserves every
key's direction and its position in the complete directed word.
-/
public theorem keys_refinement (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk) :
    refined.keys = original.keys.flatMap (PreparedBoxBoundary.descendants extra) := by
  have cellsRead : refined.entries = original.entries := by
    rw [refined.entries_eq, original.entries_eq, refined.endpoints_eq, original.endpoints_eq]
  let coarseWord := fun entry : ClearGrid.Cell curve.polynomial bank.ambient × GridSide =>
    entry.2.edges depth entry.1.box
  let fineWord := fun entry : ClearGrid.Cell curve.polynomial bank.ambient × GridSide =>
    entry.2.edges (depth + extra) entry.1.box
  let descendants := PreparedBoxBoundary.descendants extra
  calc
    refined.keys = refined.entries.flatMap fineWord := refined.keys_eq
    _ = original.entries.flatMap fineWord := congrArg (List.flatMap fineWord) cellsRead
    _ = original.entries.flatMap (fun entry => (coarseWord entry).flatMap descendants) :=
      Flatten.flatMap_congr_direct fineWord (fun entry => (coarseWord entry).flatMap descendants)
        original.entries (fun entry _ => entry.2.edges_descendants depth extra entry.1.box entry.1.box_proper)
    _ = (original.entries.flatMap coarseWord).flatMap descendants :=
      (Flatten.flatMap_assoc_direct coarseWord descendants original.entries).symm
    _ = original.keys.flatMap descendants :=
      congrArg (fun keys => keys.flatMap descendants) original.keys_eq.symm

/-- Read the descendant expansion directly at the two actual residual position lists.

Each cached position reads its own original incidence origin and signed
occurrence. The equality keeps the exact key order of both lists.
-/
public theorem positions_keys_refinement (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk) :
    refined.positions.map (fun position => (fineBoundary.origins.get position).occurrence.key) =
      (original.positions.map (fun position => (coarseBoundary.origins.get position).occurrence.key)).flatMap
        (PreparedBoxBoundary.descendants extra) :=
  refined.positions_keys.trans ((keys_refinement original refined).trans
    (congrArg (fun keys => keys.flatMap (PreparedBoxBoundary.descendants extra)) original.positions_keys.symm))

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
