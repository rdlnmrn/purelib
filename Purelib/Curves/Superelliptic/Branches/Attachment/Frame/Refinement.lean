module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Children
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The signed original infinity-frame child on the actual attached residual -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors (Occurrence)
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}
  {oldSides : realized.SidePreparation} {oldAssembly : Incidence realized.meshes}
  {oldBoundary : oldAssembly.BoundaryPreparation oldSides.sides}
  {oldSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior}

/-- The original paid frame child projects to the exact surviving attached residual edge.

Both occurrence tables use refinements of the same retained cell mesh and
the same native perimeter. The bounded child supplies its original signed
position and incoming sheet, and the cap attachment uses that exact fine
vertex assembly.
-/
theorem subdivision_child_mem (attached : FrameAttachment fineRealized caps)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    {sheet : Fin sheets} {intervals : List Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineRealized.sewn.1 (oldOccurrences.get source) fine.1 sheet intervals)
    (child : Fin (2 ^ fine.1)) :
    let index := Fin.cast word.edges_length.symm child
    VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
      (VertexSewing.OrientedEdge.map (fineRealized.identified.cellMap (oldOccurrences.get source).face)
        (word.edges[index.val]'index.isLt)) ∈
          attached.1.val.family.attachment.indexed.triangulation.boundary := by
  let index := Fin.cast word.edges_length.symm child
  let position := FrameSources.refinementSource oldSources attached.2.1 source child
  let witness := attached.occurrence_mem position (word.incoming index)
  have same := FrameSources.subdivision_child_edge (fineIdentified := fineRealized.identified)
    oldOccurrences attached.2.2 source word child
  let liesOnFrame := fun edge : OrientedEdge fineRealized.vertices.count =>
    VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total) edge ∈
      attached.1.val.family.attachment.indexed.triangulation.boundary
  exact Eq.mp (congrArg liesOnFrame same) witness

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
