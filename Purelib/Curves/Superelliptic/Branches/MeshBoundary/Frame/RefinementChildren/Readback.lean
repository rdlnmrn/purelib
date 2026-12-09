module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Exact readbacks at one original signed refined frame source -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Riemann.Branches
open Purelib.Topology.Surface.Sewing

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

/-- The selected fine position reads the same actual signed occurrence as its original attached subdivision.

The equality is the retained ordered-lookup certificate for that fine
position. The original leaf, direction and full move cache are preserved.
-/
public theorem subdivision_child_at (originalOccurrences : original.SourceOccurrences)
    (refinedOccurrences : refined.SourceOccurrences) (source : Fin original.positions.length)
    {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (originalOccurrences.get source) extra sheet intervals)
    (child : Fin (2 ^ extra)) (position : Fin refined.positions.length)
    (read : refinementSource original refined source child = position) :
    refinedOccurrences.get position = word.childOccurrence (Fin.cast word.edges_length.symm child) :=
  (congrArg refinedOccurrences.get read.symm).trans
    (subdivision_child originalOccurrences refinedOccurrences source word child)

/-- A selected fine signed source edge is the native subdivision edge at the same child and sheet.

The original position receipt selects the exact leaf and the incoming
receipt supplies its original propagated label. The complete directed
edge reads the same two included vertex labels in the ordinary mesh.
-/
public theorem subdivision_edge_at (originalOccurrences : original.SourceOccurrences)
    (refinedOccurrences : refined.SourceOccurrences) (source : Fin original.positions.length)
    {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (originalOccurrences.get source) extra sheet intervals)
    (child : Fin (2 ^ extra)) (position : Fin refined.positions.length)
    (read : refinementSource original refined source child = position)
    (incoming : Fin degree.value)
    (sheetRead : word.incoming (Fin.cast word.edges_length.symm child) = incoming) :
    fineIdentified.occurrenceEdge (refinedOccurrences.get position) incoming =
      VertexSewing.OrientedEdge.map (fineIdentified.cellMap (originalOccurrences.get source).face)
        (word.edges.get (Fin.cast word.edges_length.symm child)) := by
  let index := Fin.cast word.edges_length.symm child
  have actual := subdivision_child_at originalOccurrences refinedOccurrences source word child position read
  let edge (occurrence : fineExteriors.Occurrence) (label : Fin degree.value) :=
    fineIdentified.occurrenceEdge occurrence label
  exact (congrArg₂ edge actual sheetRead.symm).trans (word.childOccurrence_edge fineIdentified index)

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
